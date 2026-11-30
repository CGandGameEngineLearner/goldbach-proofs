import New.Derivatives.Sharpness.H1CubicalCharacterBridge

/-!
# The masked least-degree unit from a chain of pure powers

Let `S` be a power series over `ℂ_[p]` with coefficients of norm `≤ 1`, and suppose its
coefficients of norm `1` are exactly the monomials `X_{i' n} ^ (p ^ a n)` of a chain
`n ↦ (i' n, a n)`. This is the form of the conclusion of
`Tate.LogDerivativeChain.isPurePower_logDerivative_of_cubicalFrame` for the scaled logarithmic
derivative. If every member of the chain is a positive exit exponent with the partner of the near
pair at `τ`, and the chain passes through `(τ, D.nearPairExponent p S_ex τ)`, then the integral
series `toValRingCpSeries S hS` satisfies the two hypotheses `hunit_main` and `hpure` of
`ERH.GeometricSuppliers.isLeastDegUnitModMax_maskDiag_of_purePowerModMax`, hence its conclusion.

## Main results

* `ERH.GeometricSuppliers.hunit_main_of_chain`: the hypothesis `hunit_main`.
* `ERH.GeometricSuppliers.hpure_of_chain`: the hypothesis `hpure`.
* `ERH.GeometricSuppliers.isLeastDegUnitModMax_maskDiag_of_chain`: the masked least-degree unit.
-/

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase} {D : New.Data P} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]

/-- The hypothesis `hunit_main` of `isLeastDegUnitModMax_maskDiag_of_purePowerModMax` for the
integral series `toValRingCpSeries S hS`, when the chain of unit monomials of `S` passes through
`(τ, D.nearPairExponent p S_ex τ)` at the index `n₀`. -/
theorem hunit_main_of_chain {τ : D.Φ}
    {S : MvPowerSeries D.Φ ℂ_[p]} (hS : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1)
    (i' : ℕ → D.Φ) (a : ℕ → ℕ)
    (hunit : ∀ n, ‖MvPowerSeries.coeff (Finsupp.single (i' n) (p ^ a n)) S‖ = 1)
    (n₀ : ℕ) (hτ : i' n₀ = τ)
    (he : a n₀ = D.nearPairExponent p (P.frobExitSet D.towerExp p) τ) :
    ‖(MvPowerSeries.coeff
        (Finsupp.single τ (p ^ D.nearPairExponent p (P.frobExitSet D.towerExp p) τ))
        (toValRingCpSeries S hS)).1‖ = 1 := by
  rw [← he, ← hτ]
  exact hunit n₀

/-- The hypothesis `hpure` of `isLeastDegUnitModMax_maskDiag_of_purePowerModMax` for the integral
series `toValRingCpSeries S hS`, when every unit monomial of `S` is a member
`X_{i' n} ^ (p ^ a n)` of a chain of positive exit exponents with the partner of the near pair at
`τ`. The bound on the degree is not used. -/
theorem hpure_of_chain {τ : D.Φ}
    {S : MvPowerSeries D.Φ ℂ_[p]} (hS : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1)
    (i' : ℕ → D.Φ) (a : ℕ → ℕ)
    (hclass : ∀ β : D.Φ →₀ ℕ, ‖MvPowerSeries.coeff β S‖ = 1 →
      ∃ n, β = Finsupp.single (i' n) (p ^ a n))
    (hexit : ∀ n, 0 < a n ∧ a n ∈ P.frobExitSet D.towerExp p (i' n) ∧
      P.partner D.towerExp p (a n) (i' n) =
        P.partner D.towerExp p (D.nearPairExponent p (P.frobExitSet D.towerExp p) τ) τ) :
    ∀ β : D.Φ →₀ ℕ,
      β.degree ≤ p ^ D.nearPairExponent p (P.frobExitSet D.towerExp p) τ →
      ‖(MvPowerSeries.coeff β (toValRingCpSeries S hS)).1‖ = 1 →
      ∃ (i'' : D.Φ) (a' : ℕ), 0 < a' ∧ a' ∈ P.frobExitSet D.towerExp p i'' ∧
        P.partner D.towerExp p a' i'' =
          P.partner D.towerExp p (D.nearPairExponent p (P.frobExitSet D.towerExp p) τ) τ ∧
        β = Finsupp.single i'' (p ^ a') := by
  intro β _ hβ
  obtain ⟨n, hn⟩ := hclass β hβ
  exact ⟨i' n, a n, (hexit n).1, (hexit n).2.1, (hexit n).2.2, hn⟩

/-- **The masked least-degree unit from a chain of pure powers.** For `p ≤ D.k` coprime to
`P.q₁ D.towerExp` and `τ` in a near pair: if the unit monomials of the integral series `S` are
exactly the members `X_{i' n} ^ (p ^ a n)` of a chain of positive exit exponents with the partner
of the near pair at `τ`, and the chain passes through `(τ, D.nearPairExponent p S_ex τ)`, then the
masked series of `toValRingCpSeries S hS` has its least-degree unit at
`X_τ ^ (p ^ D.nearPairExponent p S_ex τ)`. -/
theorem isLeastDegUnitModMax_maskDiag_of_chain
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    {τ : D.Φ}
    (hτ_mem : τ ∈ @Finset.filter D.Φ (fun σ ↦ ∃ e, D.IsNearPair p (P.frobExitSet D.towerExp p) σ e)
      (Classical.decPred _) Finset.univ)
    {S : MvPowerSeries D.Φ ℂ_[p]} (hS : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1)
    (i' : ℕ → D.Φ) (a : ℕ → ℕ)
    (hunit : ∀ n, ‖MvPowerSeries.coeff (Finsupp.single (i' n) (p ^ a n)) S‖ = 1)
    (hclass : ∀ β : D.Φ →₀ ℕ, ‖MvPowerSeries.coeff β S‖ = 1 →
      ∃ n, β = Finsupp.single (i' n) (p ^ a n))
    (hexit : ∀ n, 0 < a n ∧ a n ∈ P.frobExitSet D.towerExp p (i' n) ∧
      P.partner D.towerExp p (a n) (i' n) =
        P.partner D.towerExp p (D.nearPairExponent p (P.frobExitSet D.towerExp p) τ) τ)
    (n₀ : ℕ) (hτ : i' n₀ = τ)
    (he : a n₀ = D.nearPairExponent p (P.frobExitSet D.towerExp p) τ) :
    let S_ex := P.frobExitSet D.towerExp p
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun σ ↦ ∃ e, D.IsNearPair p S_ex σ e)
      (Classical.decPred _) Finset.univ
    IsLeastDegUnitModMax (maskDiag Φ₀ (toValRingCpSeries S hS))
      (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)) :=
  isLeastDegUnitModMax_maskDiag_of_purePowerModMax hcop hk hτ_mem
    (hunit_main_of_chain hS i' a hunit n₀ hτ he) (hpure_of_chain hS i' a hclass hexit)

end ERH.GeometricSuppliers
